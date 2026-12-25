import './media.js';
import { MediaQuery } from 'svelte/reactivity';

export function run(log) {
	const q = '(min-width: 14px)';
	const mq = new MediaQuery(q);
	let first = true;
	const d = $derived.by(() => {
		const v = mq.current;
		if (first) {
			first = false;
			window.__specMedia.set(q, true);
		}
		return v;
	});
	return $effect.root(() => {
		$effect(() => {
			log.push(d);
		});
	});
}
