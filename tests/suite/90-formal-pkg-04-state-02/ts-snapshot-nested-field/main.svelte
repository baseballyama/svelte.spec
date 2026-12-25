<script lang="ts">
	class C {
		x = (($state.snapshot({ n: 1 }) as unknown)! satisfies any);
	}
	new C();
</script>
