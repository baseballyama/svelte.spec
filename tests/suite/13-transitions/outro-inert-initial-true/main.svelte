<script>
	import { installInert } from './inert.js';

	installInert();

	let visible = $state(true);
	const initial = true;

	function slide(_, params) {
		return params;
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<button class="a" transition:slide={{ duration: 100 }}>a</button>
	<button class="b" out:slide={{ duration: 100 }}>b</button>
	<button class="c" inert={initial} out:slide={{ duration: 100 }}>c</button>
{/if}
