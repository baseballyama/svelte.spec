<script module lang="ts">
	declare class AmbientA {
		accessor x: number;
		@decorator y: number;
	}
	export declare class AmbientB {
		accessor x: number;
		@decorator y: number;
	}
</script>

<p>{typeof AmbientA} {typeof AmbientB}</p>
