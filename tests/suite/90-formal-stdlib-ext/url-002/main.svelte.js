import { SvelteURL } from 'svelte/reactivity';

export { SvelteURL };

/** An effect that constructs a SvelteURL from `src`: it reads `src.href` through ToString. */
export function watch(src) {
	const seen = [];
	const destroy = $effect.root(() => {
		$effect(() => {
			seen.push(new SvelteURL(src).href);
		});
	});
	return { seen, destroy };
}
