<script lang="ts">
	function dec(c: any) {
		return c;
	}
</script>

<p>{(() => {
	@dec
	class A {}
	return typeof A;
})()}</p>
