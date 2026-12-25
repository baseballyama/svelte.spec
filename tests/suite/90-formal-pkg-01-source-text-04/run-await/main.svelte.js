import { out, seen } from './log.js';

let error = null;
try {
	await import('./importer.svelte.js');
} catch (e) {
	error = e;
}
export { out, seen, error };
