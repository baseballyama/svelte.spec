<script>
	import { installInert } from './inert.js';

	installInert();

	let visible = $state(true);
	let flag = $state(false);

	function t(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => (flag = !flag)}>flag</button>

{#if visible}
	<p transition:t></p>
	<span in:t></span>
	<b inert={flag} transition:t></b>
{/if}
