<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values in each step: 0 on the server, 1 at hydration, then one step per update. */
	const S = [{"src":"asrc","href":"ahref","title":"atitle","data_n":"0","h":"<b>x</b>"},{"src":"bsrc","href":"bhref","title":"btitle","data_n":"1","h":"<i>y</i>"},{"src":"bsrc","href":"bhref","title":"ctitle","data_n":"2","h":"<i>y</i>"},{"src":"bsrc","href":"bhref","title":"ctitle","data_n":"3","h":"z"},{"src":"bsrc","href":"bhref","title":"atitle","data_n":"4","h":"z"},{"src":"bsrc","href":"bhref","title":"atitle","data_n":"5","h":"z"}];
	let i = $state(start);
	const v = $derived(S[i]);

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output><a src={v.src} href={v.href} title={v.title} data-n={v.data_n} /><span>{@html v.h}</span></output>
<button onclick={() => i++}>next</button>
