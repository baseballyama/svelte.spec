<script>
	import Grandchild from './Grandchild.svelte';

	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value.a = 5)}>{value.a}</button>
<Grandchild bind:value />
