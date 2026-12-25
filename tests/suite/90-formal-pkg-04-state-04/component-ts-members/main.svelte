<script lang="ts">
	class C0 {
		declare x: number;
		x = $state(0);
	}

	class C1 {
		x() {}
		declare x: number;
	}

	abstract class C2 {
		abstract x(): void;
		x = $state(0);
	}

	abstract class C3 {
		abstract get x(): number;
		constructor() {
			this.x = $state(0);
		}
	}
</script>
