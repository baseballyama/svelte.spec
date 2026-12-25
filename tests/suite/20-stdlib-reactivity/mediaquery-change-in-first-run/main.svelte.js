import './media.js';
import { MediaQuery } from 'svelte/reactivity';

export function run(log) {
	const q = '(min-width: 13px)';
	const mq = new MediaQuery(q);
	let first = true;
	return $effect.root(() => {
		$effect(() => {
			log.push(mq.current);
			if (first) {
				first = false;
				window.__specMedia.set(q, true);
			}
		});
	});
}
