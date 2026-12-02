<output>
	<span>{await null}</span>
	<span>{await undefined}</span>
	<span>{await 0}</span>
	<span>{await ''}</span>
	<span>{await NaN}</span>
	<span>{await Promise.resolve('日本語 ✓')}</span>
	<span title={await null}>a</span>
	<span title={await undefined}>b</span>
</output>
