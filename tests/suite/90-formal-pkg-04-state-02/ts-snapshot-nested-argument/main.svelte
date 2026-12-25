<script lang="ts">
	console.log((($state.snapshot({ n: 1 }) as unknown)! satisfies any));
</script>
