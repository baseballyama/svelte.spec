<script>
	import Widget from './Widget.svelte';
	let x = $state(1);
</script>

<Widget a="{x}" />
