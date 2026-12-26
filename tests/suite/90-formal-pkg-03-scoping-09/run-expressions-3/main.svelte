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
	log(id<any>(((next() as any) - id<any>((((false && ('p' in o)) as unknown as any) ? ((7 as any) * a) : add((<any>a), id<any>(o!.p)))))));
	log(((((typeof id<any>(((id<any>)(false) ? (a as any) : (o.p as any)))))! + (((next() as any) * ((7 + (id<any>)(b)) as unknown as any)) as any)) as unknown as any));
	log((<any>(((('p' in o) ? ((o as any).p as unknown as any) : ((o as any).p as unknown as any)) < (((<any>('p' in o)) ? (7)!! : (o as any).p))!!) && !id<any>((o!.p < b)))));
	log((add(next(), (((id<any>)(add(a, (o.p as any))) - (((true satisfies unknown) ? (o!.p as any) : (<any>7)) satisfies unknown)) satisfies unknown)))!!);
	log(((((id<any>(((a as unknown as any) === (a)!!)) && (((7)!! < (7)!!))!) as unknown as any) ? (<any>(typeof (((o.p)! - o.p))!)) : (((('p' in o) && true))!! ? (id<any>)(((('p' in o) as unknown as any) ? ('z' as unknown as any) : (o.q satisfies unknown))) : (('z' + (o!.p as any)) satisfies unknown))) as any));
	log((((next() as unknown as any) === (((add((o.p as any), (a)!!) as unknown as any) * (add(o.p, (7 as unknown as any)) satisfies unknown)))!!) as any));
	log((id<any>(next()) - (next() as any)));
	log(((id<any>)(((('p' in o) && id<any>(false)) && (((<any>o!.p) === (<any>(o as any).p)))!)) ? ((((id<any>)(o!.p) < a) ? (id<any>)((id<any>(o.q) + id<any>(o!.p))) : ((typeof id<any>(a)) as unknown as any)))!! : id<any>((((typeof ((o as any).p)!))! + add((b)!!, 7)))));
	log(((id<any>(((((id<any>)(('p' in o)) || false))! && (a === a))) || (<any>((<any>(o!.p < (7 satisfies unknown))) && ((<any>o.p) < (b)!!)))) as any));
	log((next())!);
	log((((((((false)!! ? (o['q'] satisfies unknown) : ((o as any)['q' as string] satisfies unknown)) as any) + (((id<any>)(b) - (7)!!) as unknown as any)) satisfies unknown) + next()) satisfies unknown));
	log((((((next() satisfies unknown) * (((false)!! ? id<any>(b) : (id<any>)(o.p)) satisfies unknown)) satisfies unknown) < (<any>((((id<any>)(o!.p) - (b)!))! * ((o.p satisfies unknown) + (o!.p as any))))) as any));
	log(calls);
</script>

<p>{(((((o['q'] satisfies unknown) + (a satisfies unknown)) + ((id<any>(a) - (o!.p)!) as unknown as any)) + id<any>((add(id<any>(b), (o as any).p) + ((id<any>)(7) - (a as any))))) as unknown as any)}|{(id<any>)((id<any>(((((o as any).p)! - (id<any>)(b)) < (add((id<any>)(b), ((o as any).p)!!) as unknown as any))) && (id<any>)(((((<any>o.p) === (id<any>)(o.p)))!! || (((<any>('p' in o)) && true) satisfies unknown)))))}|{((typeof (((((b satisfies unknown) + (<any>(o as any).p)) as any) - ((((o as any).p as any) + (<any>o.p)) satisfies unknown)))!!) as any)}|{(add((id<any>)(((b)!! - id<any>((o as any).p))), (b - (b as any))) < (((((a)! * (a)!) as unknown as any) + ((o.p + (o.p)!))!))!!)}</p>
