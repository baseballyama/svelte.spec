<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = function () { return (log('v14', undefined), s3++); };
	s1 = function () { return log('v15', undefined); };
	setC0(undefined);

	export const steps = {
		"(s0 = () => log('v7', d1))": () => (s0 = () => log('v7', d1)),
		"(s1 = () => log('v8', s2))": () => (s1 = () => log('v8', s2)),
		"(s2 = 10)": () => (s2 = 10),
		"setC0(() => log('v9', d1))": () => setC0(() => log('v9', d1)),
		"fire(2, 'ping')": () => fire(2, 'ping'),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 11)": () => (s2 = 11),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = () => ((log('v10', undefined), s3++)))": () => (s0 = () => ((log('v10', undefined), s3++))),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 12)": () => (s2 = 12),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s2 = 13)": () => (s2 = 13),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = function () { return (log('v11', undefined), s3++); })": () => (s0 = function () { return (log('v11', undefined), s3++); }),
		"(s1 = function () { return log('v12', $effect.tracking()); })": () => (s1 = function () { return log('v12', $effect.tracking()); }),
		"(s2 = 14)": () => (s2 = 14),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s2 = 15)": () => (s2 = 15),
		"(s0 = null)": () => (s0 = null),
		"(s2 = 16)": () => (s2 = 16),
		"setC0(null)": () => setC0(null),
		"fire(4, 'click')": () => fire(4, 'click'),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = () => log('v13', s2))": () => (s1 = () => log('v13', s2)),
		"(s2 = 17)": () => (s2 = 17),
		"setC0('text')": () => setC0('text')
	};
</script>

<div data-n="0" onclick={c0} onping={s1}>
	<div data-n="1" onping={function () { return (log('v1', undefined), s3++); }}>
		<div data-n="2" onping={() => log('v2', undefined)} onpingcapture={log('v3', s2) ? (s2 ? s0 : s1) : s0}></div>
	</div>
</div>
<div data-n="3" {...{}} onping={() => log('v4', $effect.tracking())} onpingcapture={() => log('v5', undefined)}>
	<div data-n="4" {...{}} onclick={[...[(s3 ? d0 : null)]][0]} onpingcapture={() => log('v6', s2)}></div>
</div>
