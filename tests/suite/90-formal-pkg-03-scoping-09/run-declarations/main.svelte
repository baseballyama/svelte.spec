<script lang="ts">
	import { log } from './log.js';
	interface I {
		a: number;
	}
	type T = I | string;
	declare const ambient: number;
	declare let other: string, third: I;
	declare function gone(x: number): void;
	declare class Gone {
		x: number;
		m(): void;
	}
	declare module 'nowhere' {
		interface J {}
	}
	declare global {
		interface Window {
			x: number;
		}
	}
	namespace Types {
		export type U = T;
		export declare const v: number;
		namespace Inner {}
	}
	function over(x: string): string;
	function over(x: number, y: number): number;
	function over(x: any, y?: any): any {
		return y ? x + y : x;
	}
	log(over('a'), over(1, 2));
	log(typeof over);
</script>

<p>{over(3, 4)}|{over('z') as string}</p>
