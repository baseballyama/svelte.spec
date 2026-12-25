<script lang="ts">
	console.log((($state({ n: 1 }) as unknown)! satisfies any));
</script>
