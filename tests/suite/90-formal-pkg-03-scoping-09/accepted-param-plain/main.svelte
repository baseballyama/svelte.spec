<script lang="ts">
	class C {
		x: number;
		constructor(x: number, y?: string, z: any = 1, ...rest: any[]) {
			this.x = x;
		}
	}
	new C(1);
</script>
