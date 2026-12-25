<script>
	import Row from './Row.svelte';
	let selected = $state('b');
</script>

<select bind:value={selected}><option value="a">a</option><Row /><option value="b">b</option></select>
