<script lang="ts">
	class C {
		constructor() {
			(this as any)['x' as const] = 1;
			this.x = $state(0);
		}
	}
</script>
