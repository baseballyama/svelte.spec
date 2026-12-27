<script>
	import { page } from './page.js';

	let s0 = $state(1);
	let s1 = $state(0);
	let d0 = $derived.by(() => { const v0 = s0; return v0 > 3; });
	export const used = { page };

	Object.assign(page, {
		watch: [() => d0],
		run: [
			() => { s1 = 9; },
			() => { s0 = 2; },
			() => { s0 = 5; },
			() => { s0 = 6; }
		]
	});
</script>

<input type="checkbox" data-el bind:indeterminate={d0} />
<b data-text="parent">{#if true}{d0}{/if}</b>
