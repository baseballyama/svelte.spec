<script>
	let v = $state();
	let multiple = $state('a');
</script>

<select bind:focused={v} {multiple}></select>
