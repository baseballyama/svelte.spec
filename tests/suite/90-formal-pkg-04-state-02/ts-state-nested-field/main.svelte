<script lang="ts">
	class C {
		x = (($state({ n: 1 }) as unknown)! satisfies any);
	}
	new C();
</script>
