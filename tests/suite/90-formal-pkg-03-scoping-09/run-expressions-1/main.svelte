<script lang="ts">
	import { log } from './log.js';
	let a: number = 3;
	let b: number = 4;
	let s: string = 'x';
	let calls: number = 0;
	const o: any = { p: 2, q: 'y' };
	function id<T>(x: T): T {
		return x;
	}
	function add(x: number, y: number): number {
		return x + y;
	}
	function next(): number {
		calls++;
		return calls;
	}
	log(((id<any>)(add((((true as unknown as any) ? o!.p : (id<any>)(a)) satisfies unknown), (<any>(o!.p - b)))) * (add((((o.p satisfies unknown) + (b satisfies unknown)))!, add(7, (o as any).p)) as any)));
	log(id<any>(((((true || (true satisfies unknown)) || (!(id<any>)(('p' in o)))!!))! ? (((((s satisfies unknown) + (o!.p)!))!! + (((o!.p)!! + id<any>(7)) as any)) satisfies unknown) : ((((a < id<any>(o!.p)) as any) ? (id<any>)((typeof (o!.p satisfies unknown))) : ((((o as any)['q' as string] as unknown as any) + (b)!!) as any)))!)));
	log(id<any>(((id<any>)((((((o as any).p)! === ((o as any).p as any)) as any) && (((a as unknown as any) < (<any>b)) as any))) || ((((id<any>(b) + o!.p) as any) < (<any>add((<any>(o as any).p), (o.p as unknown as any)))) as unknown as any))));
	log((<any>add(((((id<any>)(false) && ('p' in o)) ? (add(((o as any).p)!, o.p) satisfies unknown) : (id<any>)(((<any>false) ? (a satisfies unknown) : (o.p)!))) as unknown as any), ((id<any>)(next()) - (add(a, (o.p as any)) as any)))));
	log(((((((typeof (b satisfies unknown)) as any) + (next() satisfies unknown)) as unknown as any) + ((((<any>b) === (<any>7)) ? id<any>(add((b satisfies unknown), (o.p as unknown as any))) : (((b satisfies unknown) + (a)!))!) satisfies unknown)))!!);
	log((!(((<any>(true || ('p' in o))) && ((true && id<any>(true)))!!) satisfies unknown))!);
	log((id<any>)(((id<any>)(add((((false as any) ? a : (b as any)))!, (((o!.p satisfies unknown) - (a)!))!)) * (((id<any>)((o.p === o!.p)) ? (add((b as unknown as any), id<any>((o as any).p)))! : ((((o as any).p as any) * (id<any>)(b)))!) as unknown as any))));
	log(((typeof id<any>(((<any>add((7 as any), (o!.p satisfies unknown))) * (((o!.p as any) * (b)!) satisfies unknown)))))!!);
	log(((id<any>(!(!(true as unknown as any) as any)) || (((o.p)!! - ((o as any).p)!) < id<any>(((o.p satisfies unknown) - (a satisfies unknown))))))!!);
	log(next());
	log(id<any>((typeof ((((o!.p)!! < (7 satisfies unknown)) as any) ? (id<any>(true) ? id<any>(o!.p) : (id<any>)((o as any).p)) : (add((<any>o.p), (b)!!))!))));
	log(!((((id<any>(('p' in o)) ? (o.p satisfies unknown) : (<any>o!.p)) satisfies unknown) === id<any>(((<any>(o as any).p) - (b)!))) as unknown as any));
	log(calls);
</script>

<p>{((typeof (id<any>)(((((<any>true) ? a : ((o as any).p)!))! + ((7)! + (<any>a))))))!!}|{(!!!false satisfies unknown)}|{((typeof (((id<any>)(b) - (7)!!) - (((('p' in o))! ? (7 as unknown as any) : id<any>(a)) as any))))!!}|{(!((((((o as any).p)!! < ((o as any).p as any)))!! && (((7 as any) < (o.p)!!))!!) satisfies unknown) as unknown as any)}</p>
