import { flushSync } from 'svelte';

export function createCounter() {
	let count = $state(0);
	return {
		get count() {
			return count;
		},
		increment() {
			count += 1;
		}
	};
}

export class Toggle {
	on = $state(false);
	flip() {
		this.on = !this.on;
	}
}

export function run() {
	const log = [];
	const counter = createCounter();
	const toggle = new Toggle();
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(`${counter.count} ${toggle.on}`);
		});
	});
	flushSync();
	counter.increment();
	toggle.flip();
	flushSync();
	stop();
	return log;
}
