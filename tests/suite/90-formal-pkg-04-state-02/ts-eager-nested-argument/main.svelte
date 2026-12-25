<script lang="ts">
	console.log((($state.eager({ n: 1 }) as unknown)! satisfies any));
</script>
