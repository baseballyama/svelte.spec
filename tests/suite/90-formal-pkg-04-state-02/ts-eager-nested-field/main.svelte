<script lang="ts">
	class C {
		x = (($state.eager({ n: 1 }) as unknown)! satisfies any);
	}
	new C();
</script>
