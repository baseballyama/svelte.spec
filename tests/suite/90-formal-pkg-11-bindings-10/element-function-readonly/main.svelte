<script>
	import { page, log } from './page.js';

	let s0 = $state(-1);
	let s1 = $state(7);
	export const used = { page };

	Object.assign(page, {
		watch: [() => s0, () => s1],
		run: [
			() => { s0 = 5; s1 = 6; }
		]
	});
</script>

<img alt="" data-el bind:naturalWidth={null, (v) => { log('set a', v); s0 = v; }} />
<img alt="" data-el bind:naturalWidth={() => { const v0 = s1; log('get b', v0); throw 'called'; }, (v) => { log('set b', v); }} />
<b data-text="a">{#if true}{s0}{/if}</b>
