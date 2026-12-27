<script>
	import { page, child, log } from './page.js';
	import A from './A.svelte';
	import B from './B.svelte';

	let Comp = $state(A);
	let s1 = $state(1);
	let s2 = $state();
	let s3 = $state();
	let s4 = $state(5);
	{ const v0 = { k: 2 }; s2 = v0; }
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s1, () => s2.k, () => s3, () => s4],
		run: [
			() => { Comp = B; },
			() => { s1 = 14; },
			() => { Comp = undefined; },
			() => { s1 = 15; },
			() => { Comp = A; }
		]
	});
</script>

<b data-text="parent">{#if true}{s1}{/if}</b>
<svelte:component this={Comp}
	bind:x={s1}
	bind:y={s2.k}
	bind:z={() => { const v0 = s4; log('get z', v0); return v0; }, (v) => { log('set z', v); s4 = v; }}
	bind:this={s3}
/>
