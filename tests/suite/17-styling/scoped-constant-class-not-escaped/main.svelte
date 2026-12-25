<script>
	const variant = '[&>*]:a';
	let on = $state(true);
</script>

<span class="b {variant}">x</span>
<i class="b a&b" class:on>y</i>

<style>
	.b {
		color: red;
	}
</style>
