<script lang="ts">
	namespace N {
		export type A = 1;
		export interface I {}
		export namespace M {
			export type B = 2;
		}
	}
	declare module 'x' {
		export type Y = number;
	}
	declare global {
		interface Window {
			z: number;
		}
	}
	let a: N.A = 1;
</script>

<p>{a}</p>
