import { flushSync } from 'svelte';

export function run() {
	const target = Object.defineProperty({ get acc() { return 1; } }, 'fixed', { value: 1, configurable: true });
	const p = $state(target);
	const log = [];
	const stop = $effect.root(() => {
		$effect(() => void log.push('acc ' + ('acc' in p)));
		$effect(() => void log.push('fixed ' + ('fixed' in p)));
		$effect(() => void log.push('inherited ' + typeof p.toString));
		$effect(() => void log.push('inherited in ' + ('valueOf' in p)));
	});
	flushSync();
	const first = log.splice(0);
	delete p.acc;
	delete p.fixed;
	Object.defineProperty(p, 'toString', { value: 1 });
	delete p.valueOf;
	flushSync();
	stop();
	return [first, log, 'acc' in p, 'fixed' in p, p.toString, 'valueOf' in p];
}
