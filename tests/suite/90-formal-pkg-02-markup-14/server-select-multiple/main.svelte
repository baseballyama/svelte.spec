<script>
	let v0 = $state(1);
	let v1 = $state('1');
	let v2 = $state(0);
	let v3 = $state(NaN);
	let v4 = $state(true);
	let v5 = $state(null);
	let v6 = $state(undefined);
	let v7 = $state('');
	let xs = $state([NaN, '1', -0, undefined]);
	let no = $state(false);
	let sp = $state({ multiple: true, value: ['1'] });
</script>

<select multiple value={xs}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select multiple={v4} value={xs}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select multiple={no} value={xs}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select multiple value={v1}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select {...sp}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select multiple value={xs}><option value={v0} selected>s</option><option selected value={v1}>s</option></select>
