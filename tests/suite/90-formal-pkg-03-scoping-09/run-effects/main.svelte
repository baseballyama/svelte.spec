<script lang="ts">
	import { log } from './log.js';
	let n: number = 0;
	const o: any = { p: 1 };
	function step(name: string): number {
		log(name, n);
		n = n + 1;
		return n;
	}
	log((step('a') as any) + step('b')!, <number>step('c'));
	(n as any) = 10;
	(<any>n) += (step('d') satisfies number);
	n!++;
	(o.p as any) = n!;
	(o! as any).p += 5;
	log(n, o.p);
	false as boolean && (step('e') as any);
	((true as any) || step('f'))!;
	log(typeof (step<any>), n);
</script>

<p>{n!}|{(o as any).p as number}|{(n as any) > (3 as number)}</p>
