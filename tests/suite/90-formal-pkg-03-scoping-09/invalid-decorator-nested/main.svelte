<script lang="ts">
	const d: any = () => () => {};
	function f() {
		return class {
			m(a: number, @d b: string) {}
		};
	}
</script>
