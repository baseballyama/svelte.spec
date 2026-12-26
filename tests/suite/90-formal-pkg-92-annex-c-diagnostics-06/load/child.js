// Runs the program at argv[2] with the runtime package that has the module argv[3], and prints its log.
// argv[4] is the URL of jsdom, for the client runtime: loading a component needs a window.
import { registerHooks } from 'node:module';
import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

let dir = dirname(fileURLToPath(process.argv[3]));
while (!existsSync(join(dir, 'package.json')) || !JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8')).exports) {
	if (dirname(dir) === dir) throw new Error('package not found');
	dir = dirname(dir);
}
const file = join(dir, 'package.json');
const parentURL = pathToFileURL(file).href;
const { name } = JSON.parse(readFileSync(file, 'utf8'));
registerHooks({
	resolve: (specifier, context, next) => (specifier === 'svelte' || specifier.startsWith('svelte/') ? next(name + specifier.slice(6), { ...context, parentURL }) : next(specifier, context)),
	load: (url, context, next) => next(url, new URL(url).pathname.endsWith('.svelte') ? { ...context, format: 'module' } : context)
});

if (process.argv[4]) {
	const { JSDOM } = await import(process.argv[4]);
	const { window } = new JSDOM('<!doctype html>');
	for (const key of Object.getOwnPropertyNames(window)) if (!(key in globalThis)) globalThis[key] = window[key];
	Object.assign(globalThis, { window, document: window.document });
}

const logs = [];
const { log } = console;
console.log = (...args) => logs.push(args.length === 1 ? args[0] : [args[0], typeof args[1] === 'number' ? args[1] : { message: args[1]?.message }]);
await import(process.argv[2]);
log(JSON.stringify(logs));
