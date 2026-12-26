<script lang="ts">
	const d: any = () => () => {};
	class C {
		@d get x() {
			return 1;
		}
	}
</script>
