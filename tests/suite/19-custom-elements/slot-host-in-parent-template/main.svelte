<svelte:options customElement={null} />

<script>
	import './Widget.svelte';

	export let name;
</script>

<ce-t-slot-widget>
	<p>default {name}</p>
</ce-t-slot-widget>
