import { SvelteURL } from 'svelte/reactivity';

const read = (url, r) => (r === 'params' ? url.searchParams.toString() : url[r]);

/** A SvelteURL and one effect per read, which records the number of runs and the last value. */
export function make(href, reads) {
	const url = new SvelteURL(href);
	const seen = Object.fromEntries(reads.map((r) => [r, { runs: 0, last: undefined }]));
	const stop = $effect.root(() => {
		for (const r of reads)
			$effect(() => {
				const v = read(url, r);
				seen[r].runs++;
				seen[r].last = v;
			});
	});
	return { url, seen, stop };
}
