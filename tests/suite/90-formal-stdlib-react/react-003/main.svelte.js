import { SvelteURL, SvelteURLSearchParams } from 'svelte/reactivity';

const read = (o, r) => (r === 'params' ? o.toString() : o[r]);

/** The objects of the program, and one effect per reaction, which logs the values it reads at each run. */
export function make(objs, rxs) {
	const os = [];
	for (const c of objs) {
		if (c.op === 'url') {
			const u = new SvelteURL(c.href);
			os.push(u, u.searchParams);
		} else os.push(new SvelteURLSearchParams(c.init));
	}
	const log = [];
	const stop = $effect.root(() => {
		rxs.forEach((reads, e) => {
			$effect(() => {
				log.push([e, ...reads.map((x) => read(os[x.i], x.r))]);
			});
		});
	});
	return { os, log, stop };
}
