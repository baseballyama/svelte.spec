<script lang="ts">
	const d: any = () => () => {};
	class C {
		@d static m() {}
	}
</script>
