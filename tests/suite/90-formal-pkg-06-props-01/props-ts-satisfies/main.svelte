<script lang="ts">
	interface T {
		a?: number;
	}
	const p = $props() satisfies T;
</script>
