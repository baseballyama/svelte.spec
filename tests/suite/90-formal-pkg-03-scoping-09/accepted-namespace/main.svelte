<script module lang="ts">
	namespace Empty {}
	namespace N {
		export interface I {
			a: number;
		}
		export type T = I;
		export declare const x: number;
		declare function f(): void;
		declare class C {}
		export namespace M {
			type U = T;
			namespace Inner {}
		}
	}
	export namespace Types {
		export type V = N.T;
	}
	declare namespace A {
		function f(): void;
	}
	declare module 'x';
	declare module 'y' {
		export interface W {}
	}
	declare global {
		interface Window {
			y: number;
		}
	}
</script>
