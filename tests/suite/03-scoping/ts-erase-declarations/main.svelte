<script lang="ts">
	interface I {
		a: number;
	}
	type T = string | number;
	declare const ambient: number;
	declare function ambientFn(): void;
	declare class AmbientClass {}
	declare global {
		interface Window {
			scoping: number;
		}
	}
	namespace Types {
		export type U = number;
	}
	function over(x: string): string;
	function over(x: number): number;
	function over(x: any) {
		return x;
	}
	class B {
		declare d: number;
		e: number | undefined;
	}
	const b = new B();
	const result = ['d' in b, 'e' in b, over(1), typeof ambientName()].join(',');
	function ambientName(): T {
		return 'ok';
	}
</script>

<p>{result}</p>
