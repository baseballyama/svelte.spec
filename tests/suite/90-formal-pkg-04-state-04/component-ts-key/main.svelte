<script lang="ts">
	class C {
		['x' as const] = 1;
		x = $state(0);
	}
</script>
