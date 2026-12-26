import './media.js';
import { MediaQuery } from 'svelte/reactivity';

export function run(log) {
	const q = '(min-width: 15px)';
	const mq = new MediaQuery(q);
	let first = true;
	const inner = $derived.by(() => {
		log.push('inner');
		return mq.current;
	});
	const outer = $derived.by(() => {
		const v = inner;
		if (first) {
			first = false;
			window.__specMedia.set(q, true);
		}
		return v;
	});
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(outer);
		});
	});
	return { stop, read: () => inner };
}
