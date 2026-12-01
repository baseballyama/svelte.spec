<script>
	let v = $state();
	let t = $state("text");
</script>

<select bind:focused={v} {...{}} multiple="{t}"></select>
