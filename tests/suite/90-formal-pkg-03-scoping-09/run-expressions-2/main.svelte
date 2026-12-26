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
	log((<any>next()));
	log((<any>((((!(true satisfies unknown) satisfies unknown) || (!(true as unknown as any) as any)))!! ? (id<any>)((id<any>(((false)!! ? ('z' as any) : (id<any>)(o.q))) + (id<any>)((id<any>(o.p) - (b satisfies unknown))))) : ((typeof add(((o as any).p as unknown as any), ((o as any).p)!)) satisfies unknown))));
	log((add(((('p' in o) ? (a satisfies unknown) : (b as unknown as any)) satisfies unknown), (((o.p as any) * (b satisfies unknown)))!) < (next() as any)));
	log((((<any>add((add((b)!!, (b)!))!!, (((o.p)! * (id<any>)(o!.p)) satisfies unknown))) + id<any>(((((o!.p as any) * (<any>a)) as unknown as any) + (((o.p)! - (o!.p satisfies unknown)))!))) as any));
	log((<any>((((!(('p' in o) satisfies unknown) satisfies unknown) && (((false as any) || (false as unknown as any)))!))!! ? (((((<any>('p' in o)) || ('p' in o)))!! ? ((('p' in o) satisfies unknown) ? ('z' as unknown as any) : id<any>('z')) : (((('p' in o))!! ? o.q : o.q) as any)) as unknown as any) : (<any>((b < (o!.p)!!) ? ((id<any>(true) ? 'z' : (o['q'] as any)) satisfies unknown) : ((false as any) ? (id<any>)(o['q']) : (s as unknown as any)))))));
	log(((((id<any>(next()) + (((o.p)!! + (o.p)!!))!) satisfies unknown) === (id<any>)(((id<any>)(((<any>false) ? o.p : (o.p)!)) + (((id<any>)(true) ? ((o as any).p as any) : (<any>o.p)) as any)))))!);
	log((next() as any));
	log((((((7 satisfies unknown) < id<any>(7)) && ((o.p)! === (7 satisfies unknown))))! ? ((((true)!! && (false)!) as any) ? (typeof a) : (false ? ('z' satisfies unknown) : (o['q'])!)) : ((((id<any>(true) || (<any>true)))! ? ((typeof (id<any>)(o.p)))!! : (((id<any>)(s) + (<any>o.p)) as any)))!));
	log((((<any>(id<any>(!(true)!) ? (((<any>false) ? (b as unknown as any) : (o!.p)!))!! : (((7 as unknown as any) * (<any>b)))!)) === ((((id<any>)(b) === (<any>o.p)) ? ((((o as any).p as unknown as any) + o.p) as any) : add(((o as any).p as any), (id<any>)((o as any).p))))!!) as any));
	log((((((!(id<any>)(('p' in o)))!! || ((o!.p < (o!.p as any)) as any)) as any) ? id<any>(((((<any>7) - o.p) as any) - (id<any>)(((o as any).p * (o.p as unknown as any))))) : (((((a)!! < (7)!!) as unknown as any) ? (((<any>('p' in o)) ? (o!.p)!! : ((o as any).p as any)) satisfies unknown) : next()) as unknown as any)))!);
	log((((((((('p' in o) satisfies unknown) && (false as any)))!! || (id<any>)(((id<any>)(('p' in o)) && (false)!))))! ? ((((('z' as any) + (id<any>)(7)) satisfies unknown) + (<any>((o.p)!! + (o.p)!))) satisfies unknown) : (((((true as unknown as any) ? o.q : ('z')!!) as any) + (add(7, a) as any)))!))!);
	log((((!((id<any>(true) || id<any>(true)) as unknown as any))! && (!(id<any>)(((<any>true) || (false)!)) as any)) as any));
	log(calls);
</script>

<p>{((((typeof ((id<any>(false) ? id<any>(b) : (o!.p)!))!!))! + (((((7)! === (o!.p as any)) as any) ? (<any>((7)!! * id<any>(7))) : (<any>((id<any>)(('p' in o)) ? (7 as any) : (a)!))))!) as any)}|{!(<any>!((false && ('p' in o)))!)}|{((((id<any>)((b * (id<any>)(a))) === (add(id<any>(o!.p), id<any>((o as any).p)))!) satisfies unknown) ? ((((('p' in o) as any) ? (a satisfies unknown) : (o!.p satisfies unknown)) as unknown as any) + (id<any>)(((b)! * (o!.p)!!))) : (<any>((((id<any>)(o!.p) - id<any>(7)) satisfies unknown) * id<any>((id<any>((o as any).p) * (id<any>)(o!.p))))))}|{((typeof (<any>add(id<any>(((o!.p satisfies unknown) + id<any>(o!.p))), (id<any>)(((b)!! - (id<any>)(o!.p)))))) as any)}</p>
