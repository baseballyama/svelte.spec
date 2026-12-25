<p class="a"><b class="c">x</b></p>
<q class="a">x</q>
<i><u class="probe">x</u></i>

<style>
	p {
		&.a { border-top-style: dotted; }
		& > b { border-right-style: dotted; }
		& + q { border-bottom-style: dotted; }
		.zz &, q + &, & { border-left-style: dotted; }
		&.c { float: left; }
		& q { clear: both; }
		b & { position: relative; }
	}
	.c {
		p > & { table-layout: fixed; }
		q > & { vertical-align: top; }
	}
	.probe { outline-style: dotted; }
</style>
