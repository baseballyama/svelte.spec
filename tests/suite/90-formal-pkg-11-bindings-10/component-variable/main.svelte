<script>
	import { page, child } from './page.js';
	import A from './A.svelte';

	let s0 = $state(true);
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s0],
		run: [
			() => { s0 = true; }
		]
	});
</script>

<input type="checkbox" data-el bind:indeterminate={s0} />
<b data-text="parent">{#if true}{s0}{/if}</b>
<A
	bind:x={s0}
/>
