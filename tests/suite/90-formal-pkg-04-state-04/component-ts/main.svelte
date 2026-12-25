<script lang="ts">
	class C {
		x: number;
		constructor() {
			(this as any).y = 1;
			this.x = $state(0)!;
			this.x = $state(1) as number;
		}
	}
</script>
