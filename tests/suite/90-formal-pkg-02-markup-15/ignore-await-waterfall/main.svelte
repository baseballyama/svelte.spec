<script>
	import { fork } from 'svelte';

	let s = $state([0, 0, 0, 0, 0, 0, 0]);
	let d0 = $derived(s[0] + (await 1));
	// svelte-ignore await_waterfall
	let d1 = $derived(s[1] + (await 1));
	// svelte-ignore hydration_html_changed
	let d2 = $derived(s[2] + (await 1));
	//svelte-ignore hydration_html_changed, await_waterfall prose
	let d3 = $derived(s[3] + (await 1));
	// svelte-ignore hydration_html_changed await_waterfall
	let d4 = $derived(s[4] + (await 1));
	// svelte-ignore: await_waterfall
	let d5 = $derived(s[5] + (await 1));
	// other
	// svelte-ignore await_waterfall
	let d6 = $derived(s[6] + (await 1));

	export function op(i) {
		const f = fork(() => {
			s[i] = 1;
		});
		return () => f.discard();
	}
</script>

<p>{d0}{d1}{d2}{d3}{d4}{d5}{d6}</p>
