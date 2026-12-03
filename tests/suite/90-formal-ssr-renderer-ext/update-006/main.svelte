<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values in each step: 0 on the server, 1 at hydration, then one step per update. */
	const S = [{"srcset":"asrcset","href":"ahref","alt":"aalt","data_n":"0","h":"<b>x</b>"},{"srcset":"bsrcset","href":"bhref","alt":"balt","data_n":"1","h":"<i>y</i>"},{"srcset":"bsrcset","href":"bhref","alt":"aalt","data_n":"2","h":"<i>y</i>"},{"srcset":"bsrcset","href":"chref","alt":"aalt","data_n":"3","h":"<b>x</b><i>y</i>"},{"srcset":"csrcset","href":"chref","alt":"aalt","data_n":"4","h":"<i>y</i>"},{"srcset":"asrcset","href":"chref","alt":"aalt","data_n":"5","h":"<i>y</i>"}];
	let i = $state(start);
	const v = $derived(S[i]);

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output><link srcset={v.srcset} href={v.href} alt={v.alt} data-n={v.data_n} /><span>{@html v.h}</span></output>
<button onclick={() => i++}>next</button>
