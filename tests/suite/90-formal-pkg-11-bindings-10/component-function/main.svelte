<script>
	import { page, child, log } from './page.js';
	import A from './A.svelte';

	let s0 = $state(1);
	let s1 = $state(2);
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s0, () => s1],
		run: [
			() => { s0 = 7; s1 = 8; }
		]
	});
</script>

<b data-text="first">{#if true}{s0}{/if}</b>
<b data-text="second">{#if true}{s1}{/if}</b>
<A
	bind:x={() => { const v0 = s0; log('get x', v0); return v0; }, (v) => { log('set x', v); s0 = v + 100; }}
	bind:y={() => { const v0 = s1; log('get y', v0); return v0; }, (v) => { log('set y', v); }}
/>
