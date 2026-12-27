<script>
	import { page, child, log } from './page.js';
	import A from './A.svelte';

	let s0 = $state(1);
	let s1 = $state(2);
	let s2 = $state(3);
	let s3 = $state(7);
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s0, () => s1, () => s2, () => s3],
		run: [
			() => { s0 = 5; },
			() => { s1 = 6; },
			() => { s2 = 4; },
			() => { s3 = 8; },
			() => { s3 = 11; }
		]
	});
</script>

<b data-text="parent">{#if true}{s2}{/if}</b>
<A
	bind:x={s0}
	bind:y={() => { const v0 = s1; log('get y', v0); return v0; }, (v) => { log('set y', v); }}
	bind:z={s2}
	bind:w={() => { const v0 = s3; log('get w', v0); return v0; }, (v) => { log('set w', v); }}
/>
