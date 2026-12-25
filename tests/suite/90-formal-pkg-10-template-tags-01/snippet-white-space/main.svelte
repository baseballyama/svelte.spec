<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{ #snippet	f 
( x )
 }<b>{x}</b>{ /snippet }{@render f(a)}
