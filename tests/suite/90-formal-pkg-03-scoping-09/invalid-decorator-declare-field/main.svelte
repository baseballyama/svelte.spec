<script lang="ts">
	const d: any = () => () => {};
	class C {
		@d declare x: number;
	}
</script>
