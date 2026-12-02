<script lang="ts">
	function foo() {
		return (c: any) => c;
	}
	@foo()
	class Foo {}
</script>
