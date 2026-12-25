<script lang="ts">
	console.log((($state.raw({ n: 1 }) as unknown)! satisfies any));
</script>
