<script>
	import { page, log } from './page.js';

	let s0 = $state('a');
	let s1 = $state('b');
	export const used = { page };

	Object.assign(page, {
		watch: [() => s0, () => s1],
		run: [
			() => { s0 = 'e'; },
			() => { s1 = 'f'; }
		]
	});
</script>

<input data-el bind:value={() => { const v0 = s0; log('get a', v0); return v0; }, (v) => { log('set a', v); s0 = v; }} />
<input data-el bind:value={() => { const v0 = s1; log('get b', v0); return v0; }, (v) => { log('set b', v); }} />
<b data-text="a">{#if true}{s0}{/if}</b>
<b data-text="b">{#if true}{s1}{/if}</b>
