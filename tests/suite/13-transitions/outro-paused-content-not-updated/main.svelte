<script>
	import { installInert } from './inert.js';
	import Component from './Component.svelte';

	installInert();

	let outer = $state(true);
	/** @type {number | undefined} */
	let inner = $state(123);

	function outro() {
		return { duration: 100 };
	}
</script>

{#if outer}
	<div out:outro>
		{#if inner}
			{@const text = inner.toString()}
			{text} {inner.toString()}
			<Component value={inner} />
		{/if}
	</div>
{/if}

<button onclick={() => { outer = false; inner = undefined; }}>both falsy</button>
<button onclick={() => { outer = true; }}>outer truthy</button>
